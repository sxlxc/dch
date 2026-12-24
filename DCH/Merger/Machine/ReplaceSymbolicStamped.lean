module

public import DCH.Merger.Machine.ReplaceSymbolicIdentity
public import DCH.Merger.Machine.ReplaceSymbolicStaged

import Mathlib.Tactic

/-! Tie the comparisons in every executed search to the same original coordinates and tags installed at the source bases. The bridge writes target the actual stable handles in the returned store. -/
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
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

variable {u : Labelled.Core s.inner} {H : Finset Point} {loc : LocatorTable}
  {k : ℕ} {m z : Heap} {r : Tie.Mark} {q : Cell} {g : Bool}

def Stamped (u : Labelled.Core s.inner) (Y : Inputs) (H : Finset Point)
    (j : Journal) (m z : Heap) : Prop :=
  ∀r∈Tie.marks Y H,∃c∈j.C.xs r.side,
    c.point=s.code.send r ∧ u.fields c.base=r ∧
    label m c.base=Payload.source (u.fields c.base) ∧
    fetch m c.addr=Payload.source r ∧ fetch z c.addr=Payload.source r

theorem Recorded.stamped (log : Recorded I p u.raw.store.source j)
    (stored : Labelled.Stored s.code u (s.outer.pad Y) H loc) (sub : Y.points⊆s.domain)
    (scope : D⊆palette s.domain) (covers : (s.inner.pad u.raw.inputs).points⊆D.image (point s))
    (rep : Mirrors m j.start.heap D s) (keep : ∀i,fetch z i=fetch m i) : Stamped (s:=s) u Y H j m z := by
  intro r mr
  have old := Tie.mem_marks.mp mr
  have big : r∈Tie.marks (s.outer.pad Y) H :=
    Tie.mem_marks.mpr ⟨Bordered.padded _ old.1,old.2⟩
  obtain ⟨c,mc,pos,field,pay,live⟩ := log.position stored big
  have tag : Payload.source r∈palette s.domain :=
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Tie.within H sub mr)))
  obtain ⟨base,got⟩ := rep.identify scope pay (covers live) tag pos.symm
  exact ⟨c,mc,pos,field,by rw [field];exact base,got,(keep _).trans got⟩

def Verified (s : Setting) (I : Inputs) (d : Bool) (p : Point) (u : Labelled.Core s.inner)
    (Y : Inputs) (H : Finset Point) (k : ℕ) :=
  ∃ (j : Journal) (D : Finset Payload) (m z : Heap),
    Recorded I p u.raw.store.source j ∧ Eligible j I (s.inner.pad u.raw.inputs) p d ∧ Mirrors m j.start.heap D s ∧
    ∃t,Performed (s.inner.pad u.raw.inputs) j.C.toWorld s D j.start m
      (j.finite_++j.rays++[j.gap]) t z ∧ Stamped (s:=s) u Y H j m z ∧
    (∃out n,Native.Automatic j.start (Native.start j.start) m z out n t ∧
      Native.Staged j.start (Native.start j.start) m z out n t ∧
      out.length≤j.tickets.length+5 ∧ out.length≤k ∧ k=stagedTime n t out ∧ n≤j.native ∧ out.map (contacts s z)=landings (j.finite_++j.rays++[j.gap])) ∧
    ∀q∈(s.inner.pad u.raw.inputs).points,∀w,
      FingerTree.Code.read u.raw.store.source.heap (u.raw.store.loc q) 5=some w →
        lookup z (u.raw.store.loc q) 5=ptr w

theorem Measured.verified (run : Measured s I d p u.raw.store.source k)
    (stored : Labelled.Stored s.code u (s.outer.pad Y) H loc) (sub : Y.points⊆s.domain)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (s.inner.pad u.raw.inputs).points)
    (ex : exclusive I) (ex' : exclusive (s.inner.pad u.raw.inputs))
    (effect : s.inner.pad u.raw.inputs=(J)) : Verified s I d p u Y H k := by
  have absent : p∉(s.inner.pad u.raw.inputs).points := by
    rw [effect];exact absent_pivot ok legal ex gone
  obtain ⟨j,D,m,z,log,elig,_,covers,scope,rep,n,t,out,b,exec,rfl⟩ := run
  obtain ⟨_,_,exec',price,landed⟩ :=
    Journal.automatic log.history elig ok legal absent gp gp' ex ex' effect b
  obtain ⟨_,rfl,rfl,_⟩ := exec.unique exec'
  refine ⟨j,D,m,z,log,elig,rep,t,b,log.stamped stored sub scope covers rep b.payloads,
    ⟨_,_,exec,exec.stage,?_,?_,rfl,price,landed⟩,?_⟩
  · rw [←List.length_map (f:=contacts s z),landed]
    exact log.history.packet_count
  · unfold stagedTime;omega
  intro q mq w
  change FingerTree.Code.read _ (locate u.raw.store.source.es q) 5=some w →
    lookup z (locate u.raw.store.source.es q) 5=ptr w
  rw [log.names q mq]
  intro hit
  have h := log.history
  exact b.writes (actual_public_writes h.served h.sided h.final_) _ _ (h.kept q mq w hit)

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
