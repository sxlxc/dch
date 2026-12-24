module

public import DCH.Merger.Machine.ScanPivotDynamicQueue
import Mathlib.Tactic

/-! Install every suspended record in the exact segment reached by the physical trace. This also treats a parked three-block join transported across a turn. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Ordinary
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ} {old : Ptr → Bool × Bool}

variable {U : Finset Point} {w : EdgeWindows S U}
  {events : List (PhaseEvent S T G)} {bands : List (StoredBand S T G)} {r : Descriptor} {before m : ℕ}
  {log : RecordedEvents w p q s events} {table : CandidateTable S}

theorem Stop.single {v : PayloadPause f} {out : Descriptor} {k u : ℕ}
    (run : Stop (loc:=loc) heap xs v r out before k u) (old : Single r) : Single out := by
  cases run <;> exact old

theorem deliver (mem : Memory heap loc table xs)
    (frame : CandidateFrame table p.point q.point s.rows)
    (index_ : Ready heap (segmentOf xs s.rows) s r before)
    (single : ((signal p).crossing=true ∨ (signal q).crossing=true) → Single r)
    (clock_ : log.Output bands m) :
    ∃book k u,Visit heap loc w log (segmentOf xs s.rows) r before book k u ∧
      Queue heap xs table (bands.flatMap StoredBand.slots) book u ∧ k+u≤before+20068*m := by
  induction log generalizing r before bands m with
  | stop p q s =>
    rcases clock_ with ⟨same,rfl,rfl⟩|⟨f,v,ord,rows,rfl,rfl⟩
    · exact ⟨_,_,_,.collapsed same,.nil,by omega⟩
    obtain ⟨out,k,u,run,next,fee⟩ := index_.pause (mem.slice frame.backing) v
    have cost := positive f
    let arc : Archived table p q := ⟨v.saved,⟨rows,ord,f.bits,v.covered⟩,frame⟩
    refine ⟨[out],k,u,.paused v run,?_,by omega⟩
    exact .cons (r:=⟨p,q,.payload arc⟩) (m:=0) ⟨.suspended next,run.single ∘ single⟩ .nil
  | @selected p q s F H f v c same l t first last ih₁ ih₂ =>
    obtain ⟨a,b,i,j,front,back,rfl,rfl⟩ := clock_
    have win := mem.slice frame.backing
    obtain ⟨out,k,call,left,right,price⟩ := index_.divide win v
    obtain ⟨low,high⟩ := win.children v
    rw [←take_segment _ v.bound] at low left
    rw [←drop_segment _ v.bound] at high right
    obtain ⟨lf,rf⟩ := frame.ssplit v.rank v.bound
    obtain ⟨_,_,_,head,store,headFee⟩ := ih₁
      (by simpa only [SiteEnd.point,same,PayloadPivot.row,PayloadPivot.left,PayloadState.fresh] using lf)
      (.fresh low left) (fun _ => trivial) front
    obtain ⟨_,_,_,tail,kept,tailFee⟩ := ih₂
      (by simpa only [SiteEnd.point,same,PayloadPivot.row,PayloadPivot.right,PayloadState.fresh] using rf)
      (.fresh high right) (fun _ => trivial) back
    have := positive f
    rw [Pieces.bank] at price
    rw [List.flatMap_append]
    simp only [PayloadState.fresh,PayloadPivot.left,PayloadPivot.right,take_segment,drop_segment] at head tail
    exact ⟨_,_,_,.selected call head tail,store.append kept,by omega⟩
  | @inverted p q s F H f v e g hit first last ih₁ ih₂ =>
    obtain ⟨a,b,i,j,front,back,rfl,rfl⟩ := clock_
    have win := mem.slice frame.backing
    obtain ⟨out,k,call,left,right,price⟩ := index_.divide win v
    obtain ⟨low,high⟩ := win.children v
    rw [←take_segment _ v.bound] at low left
    rw [←drop_segment _ v.bound] at high right
    obtain ⟨lf,rf⟩ := frame.ssplit v.rank v.bound
    obtain ⟨_,_,runL,l,seqL,paidL⟩ := clipped .high e.point.1 low left
    obtain ⟨_,_,runR,u,seqR,paidR⟩ := clipped .low g.point.1 high right
    obtain ⟨_,_,_,head,store,headFee⟩ := ih₁ (lf.trimHigh e.point hit.left.2.le)
      (.fresh l seqL) (fun _ => trivial) front
    obtain ⟨_,_,_,tail,kept,tailFee⟩ := ih₂ (rf.trimLow g.point hit.right.1.le)
      (.fresh u seqR) (fun _ => trivial) back
    have := positive f
    rw [Pieces.bank] at price
    rw [List.flatMap_append]
    exact ⟨_,_,_,.inverted call runL runR head tail,store.append kept,by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
