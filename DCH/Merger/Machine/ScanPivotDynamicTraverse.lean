module

public import DCH.Merger.Machine.ScanPivotDynamicArchive
import Mathlib.Tactic

/-! Every recursive query, trim and child handoff in one recorded subtree is funded by the actual work in its Output proof. Both ordinary and joined inputs are covered. The output archive carries the concrete layouts for the next call. -/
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
  {log : RecordedEvents w p q s events}

theorem positive (f : PayloadQuery s p q) : 0<f.answer.2 := by
  rw [PayloadQuery.answer,clock,State.query]
  split <;> dsimp only <;> omega

theorem traverse (win : Window heap loc s.rows xs) (index_ : Ready heap xs s r before)
    (clock_ : log.Output bands m) :
    ∃book k u,Visit heap loc w log xs r before book k u ∧ Archive heap loc bands book u ∧
      k+u≤before+20068*m := by
  induction log generalizing xs r before bands m with
  | stop p q s =>
    rcases clock_ with ⟨same,rfl,rfl⟩|⟨f,v,_,_,rfl,rfl⟩
    · exact ⟨_,_,_,.collapsed same,.nil,by omega⟩
    obtain ⟨out,k,u,run,next,fee⟩ := index_.pause win v
    have cost := positive f
    have store : Archive heap loc [.normal p q v.saved] [out] u := by
      exact .save (state:=v.saved) win next .nil
    exact ⟨_,_,_,.paused v run,store,by omega⟩
  | @selected p q s F H f v c same l t first last ih₁ ih₂ =>
    obtain ⟨a,b,i,j,front,back,rfl,rfl⟩ := clock_
    obtain ⟨out,k,call,left,right,price⟩ := index_.divide win v
    obtain ⟨low,high⟩ := win.children v
    obtain ⟨_,_,_,head,store,headFee⟩ := ih₁ low (.fresh low left) front
    obtain ⟨_,_,_,tail,kept,tailFee⟩ := ih₂ high (.fresh high right) back
    have := positive f
    rw [Pieces.bank] at price
    exact ⟨_,_,_,.selected call head tail,store.append kept,by omega⟩
  | @inverted p q s F H f v e g hit first last ih₁ ih₂ =>
    obtain ⟨a,b,i,j,front,back,rfl,rfl⟩ := clock_
    obtain ⟨out,k,call,left,right,price⟩ := index_.divide win v
    obtain ⟨low,high⟩ := win.children v
    obtain ⟨_,_,_,runL,l,seqL,paidL⟩ := trim .high e.point.1 low left
    obtain ⟨_,_,_,runR,u,seqR,paidR⟩ := trim .low g.point.1 high right
    obtain ⟨_,_,_,head,store,headFee⟩ := ih₁ l (.fresh l seqL) front
    obtain ⟨_,_,_,tail,kept,tailFee⟩ := ih₂ u (.fresh u seqR) back
    have := positive f
    rw [Pieces.bank] at price
    exact ⟨_,_,_,.inverted call runL runR head tail,store.append (.inverted kept),by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
