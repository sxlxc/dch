module

public import DCH.Merger.Machine.ScanPivotDynamicSelected
import Mathlib.Tactic

/-! The physical recursions for both arms of JoinExecution use the two exact array subtrees of RefineOrdinary. No extra rank, pivot or preselected query transcript is an input. -/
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

open Reestablish
variable {U : Finset Point} {bands : List (StoredBand S T G)}
  {rec_ : Descriptor} {before time : ℕ}
  {arr : AlignedArray (UpperChain U) p.point.1 q.point.1}

inductive Issued (heap : Storage) (loc : Point → ℕ) (U : Finset Point) :
    (p q : SiteEnd S T G) → PayloadState S → AlignedArray (UpperChain U) p.point.1 q.point.1 →
    List (StoredBand S T G) → List ℕ → Descriptor → ℕ → List Descriptor → ℕ → ℕ → Prop
  | empty {p q s arr ys rec_ m} (same : p.point.1=q.point.1) :
      Issued heap loc U p q s arr [] ys rec_ m [] 0 0
  | paused {p q s arr ys rec_ m y k u} {f : PayloadQuery s p q} (v : PayloadPause f)
      (call : Stop (loc:=loc) heap ys v rec_ y m k u) :
      Issued heap loc U p q s arr [.normal p q v.saved] ys rec_ m [y] k u
  | cut {p q s arr ys rec_ m out k u v i j F H A B}
      {f : PayloadQuery s p q} {a : PayloadPivot f}
      (c : PointCertificate S T G) (same : c.origin=a.row.p)
      (pos : c.origin.1 ∈ Set.Icc p.point.1 q.point.1)
      (call : Divide heap loc ys a rec_ m out k)
      (left : Issued heap loc U p (.selected c) (.fresh a.left)
        (arr.split (upperChain_increasing U) c.origin.1 pos).left F
        (ys.take (a.rank+1)) (vacant out.left) (Dynamic.bank out.left) A i u)
      (right : Issued heap loc U (.selected c) q (.fresh a.right)
        (arr.split (upperChain_increasing U) c.origin.1 pos).right H
        (ys.drop a.rank) (vacant out.right) (Dynamic.bank out.right) B j v) :
      Issued heap loc U p q s arr (F++H) ys rec_ m (A++B) (k+i+j) (u+v)

theorem refine_arms (run : RefineOrdinary U p q s arr bands time)
    (win : Window heap loc s.rows xs) (index_ : Ready heap xs s rec_ before) :
    ∃book k n,Issued heap loc U p q s arr bands xs rec_ before book k n ∧
      Archive heap loc bands book n ∧ k+n≤before+20068*time := by
  induction run generalizing xs rec_ before with
  | empty _ _ _ _ same => exact ⟨_,_,_,.empty same,.nil,by omega⟩
  | pause arr width f stop =>
    obtain ⟨_,_,_,run,next,cost⟩ := index_.pause win stop
    exact ⟨_,_,_,.paused stop run,.save (state:=stop.saved) win next .nil,by omega⟩
  | cut arr f pivot c same pos width l r first last ih jh =>
    obtain ⟨out,k,call,left,right,price⟩ := index_.divide win pivot
    obtain ⟨low,high⟩ := win.children pivot
    obtain ⟨_,_,_,head,store,headFee⟩ := ih low (.fresh low left)
    obtain ⟨_,_,_,tail,kept,tailFee⟩ := jh high (.fresh high right)
    rw [Pieces.bank] at price
    exact ⟨_,_,_,.cut c same pos call head tail,store.append kept,by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
