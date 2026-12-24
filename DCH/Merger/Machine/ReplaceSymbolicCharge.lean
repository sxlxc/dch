module

public import DCH.Merger.Machine.ReplaceSymbolicRecovered
public import DCH.Merger.Machine.ReplaceSymbolicMeasure

public import DCH.Merger.Machine.ReplaceSymbolicAutomatic
import Mathlib.Tactic

/-! Charge the tagged search evaluations associated to the newly published source. The extra work is the actual batch clock on a single heap. It includes the transient request rows, reads the old handles and updates the same predecessor fields as Replace. -/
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

def stagedTime (n k : ℕ) (out : List (ℕ × ℕ)) := n+k+2+10*out.length

theorem stagedTime_le {v : BridgeCode.Mem} {c : Native.Cursor} {m z : Heap} {out : List (ℕ × ℕ)}
    {n k : ℕ} (run : Native.Automatic v c m z out n k) : stagedTime n k out≤n+2*k := by
  unfold stagedTime
  induction run with
  | done => simp
  | skip => omega
  | search => rw [List.length_cons]; omega

def Measured (s : Setting) (I : Inputs) (d : Bool) (p : Point) (img : SourceImage Y) (k : ℕ) :=
  ∃ (j : Journal) (D : Finset Payload) (m z : Heap),
    Recorded I p img j ∧ Eligible j I Y p d ∧ Good s D ∧ Y.points⊆D.image (point s) ∧
    D⊆palette s.domain ∧ Mirrors m j.start.heap D s ∧
    ∃n t out,Performed Y j.C.toWorld s D j.start m (j.finite_++j.rays++[j.gap]) t z ∧
      Native.Automatic j.start (Native.start j.start) m z out n t ∧ k=stagedTime n t out

theorem Recorded.measure (log : Recorded I p img j) (data : Eligible j I Y p d)
    (ok : Good s D) (scope : D⊆palette s.domain) (covers : Y.points⊆D.image (point s)) (gp : GeneralPosition Y.points)
    (old : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (prior : GeneralPosition I.points) (ex : exclusive I) (ex' : exclusive Y) (effect : Y=(J)) :
    ∃k,Measured s I d p img k := by
  obtain ⟨m,rep⟩ := realizes j.start.heap D s
  obtain ⟨z,k,run,_⟩ := log.history.run rep ok covers gp
  obtain ⟨out,n,exec,_⟩ := Journal.automatic log.history data old legal gone prior gp ex ex' effect run.batch
  exact ⟨_,j,D,m,z,log,data,ok,covers,scope,rep,n,k,out,run.batch,exec,rfl⟩

theorem Measured.links {k : ℕ} (run : Measured s I d p img k) :
    ∃ (j : Journal) (D : Finset Payload) (m z : Heap),
      Recorded I p img j ∧ D⊆palette s.domain ∧ Mirrors m j.start.heap D s ∧
      (∃n t out,Native.Automatic j.start (Native.start j.start) m z out n t ∧ k=stagedTime n t out) ∧
      ∀q∈Y.points,∀w,FingerTree.Code.read img.heap (locate img.es q) 5=some w →
        lookup z (locate img.es q) 5=ptr w := by
  obtain ⟨j,D,m,z,log,_,_,_,scope,rep,n,t,out,b,exec,time⟩ := run
  refine ⟨j,D,m,z,log,scope,rep,⟨_,_,_,exec,time⟩,?_⟩
  intro q mq w
  rw [log.names q mq]
  intro hit
  have h := log.history
  exact b.writes (actual_public_writes h.served h.sided h.final_) _ _ (h.kept q mq w hit)

theorem Measured.price {k : ℕ} (run : Measured s I d p img k)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉Y.points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition Y.points)
    (ex : exclusive I) (ex' : exclusive Y) (effect : Y=(J)) :
    k+credit Y≤credit I+editRate*(1+L.length) := by
  obtain ⟨j,D,m,z,log,data,agree,sub,_,rep,n,t,ans,b,exec,rfl⟩ := run
  have bound := data.price log.history ok legal gone gp gp' ex ex' effect
  obtain ⟨ps,out,good,trace,_⟩ := b.run
  have pre := log.history.opened
  have fee := batch_price rep agree (ready pre) pre.scene.points sub gp'.triples good trace
  have cap := fee.trans (conversion j.C.link (rays_admitted log.history.sided).2)
  obtain ⟨_,_,exec',price,_⟩ := Journal.automatic log.history data ok legal gone gp gp' ex ex' effect b
  obtain ⟨_,_,same,_⟩ := exec.unique exec'
  refine amortized (k:=j.native) ((stagedTime_le exec).trans ?_) bound
  rw [totalScale,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add (same.le.trans price) (Nat.mul_le_mul_left _ cap)

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
