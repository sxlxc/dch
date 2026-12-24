module

public import DCH.Merger.Machine.ScanPivotDynamicReplayCache
public import DCH.Merger.Machine.ScanPivotDynamicSlice
import Mathlib.Tactic

/-! One resumed numeric query. The saved coloring is evaluated with the two cached boundary observations. The children execute their ordinary searches on the new heap. -/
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
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {previous : ℕ} {old : Ptr → Bool × Bool}

open Reestablish
variable {U : Finset Point} {bands : List (StoredBand S T G)}
  {rec_ : Descriptor} {before time : ℕ}
  {arr : AlignedArray (UpperChain U) p.point.1 q.point.1}
  {patch : Gaps.Corrections} {book : List Descriptor} {work after : ℕ}

inductive Armed (patch : Gaps.Corrections) (heap : Storage) (xs : List ℕ) (s : PayloadState S) :
    Descriptor → ℕ → Prop
  | intact {d n} (ready : Ready heap xs s d n) : Armed patch heap xs s d n
  | cached {z : Index} {spent red blue}
      (ready : Loaded xs z spent (numericToken s))
      (bits : Marks s.rows.size (row xs) (Gaps.test patch heap red blue) s.old) :
      Armed patch heap xs s (.ordinary z) (credit z spent (numericToken s))

inductive InitialQuery (patch : Gaps.Corrections) (heap : Storage) (loc : Point → ℕ)
    (U : Finset Point) (p q : SiteEnd S T G) (s : PayloadState S)
    (arr : AlignedArray (UpperChain U) p.point.1 q.point.1) :
    List (StoredBand S T G) → List ℕ → Descriptor → ℕ → List Descriptor → ℕ → ℕ → Prop
  | normal {bs ys d m ds k u}
      (ready : Ready heap ys s d m)
      (call : Issued heap loc U p q s arr bs ys d m ds k u) :
      InitialQuery patch heap loc U p q s arr bs ys d m ds k u
  | empty {ys d m} (same : p.point.1=q.point.1) :
      InitialQuery patch heap loc U p q s arr [] ys d m [] 0 0
  | paused {ys spent red blue y k u} {f : PayloadQuery s p q} (v : PayloadPause f)
      {z : Index} (loaded : Loaded ys z spent (numericToken s))
      (bits : Marks s.rows.size (row ys) (Gaps.test patch heap red blue) s.old)
      (call : Pause heap ys (Gaps.test patch heap red blue) z v y k)
      (new_ : Loaded ys y u (numericToken v.saved)) :
      InitialQuery patch heap loc U p q s arr [.normal p q v.saved] ys
        (.ordinary z) (credit z spent (numericToken s)) [.ordinary y] k (credit y u (numericToken v.saved))
  | cut {ys spent red blue out k u v i j F H A B}
      {f : PayloadQuery s p q} {a : PayloadPivot f}
      (c : PointCertificate S T G) (same : c.origin=a.row.p)
      (pos : c.origin.1 ∈ Set.Icc p.point.1 q.point.1)
      {z : Index} (loaded : Loaded ys z spent (numericToken s))
      (bits : Marks s.rows.size (row ys) (Gaps.test patch heap red blue) s.old)
      (call : Cut heap loc ys (Gaps.test patch heap red blue) z a out k)
      (left : Issued heap loc U p (.selected c) (.fresh a.left)
        (arr.split (upperChain_increasing U) c.origin.1 pos).left F
        (ys.take (a.rank+1)) (vacant out.left) (Dynamic.bank out.left) A i u)
      (right : Issued heap loc U (.selected c) q (.fresh a.right)
        (arr.split (upperChain_increasing U) c.origin.1 pos).right H
        (ys.drop a.rank) (vacant out.right) (Dynamic.bank out.right) B j v) :
      InitialQuery patch heap loc U p q s arr (F++H) ys (.ordinary z)
        (credit z spent (numericToken s)) (A++B) (k+8+i+j) (u+v)

theorem InitialQuery.issued
    (log : InitialQuery patch heap loc U p q s arr bands xs rec_ before book work after) :
    Issued heap loc U p q s arr bands xs rec_ before book work after := by
  cases log with
  | normal _ call => exact call
  | empty same => exact .empty same
  | paused v loaded bits call new_ => exact .paused v (.ordinary loaded bits call new_)
  | cut c same pos loaded bits call left right =>
    exact .cut c same pos (.ordinary loaded bits call) left right

theorem initial_query (run : RefineOrdinary U p q s arr bands time)
    (win : Window heap loc s.rows xs) (index_ : Armed patch heap xs s rec_ before) :
    ∃book k n,InitialQuery patch heap loc U p q s arr bands xs rec_ before book k n ∧
      k+n≤before+20068*time := by
  cases index_ with
  | intact ready =>
    obtain ⟨_,_,_,call,_,bill⟩ := refine_arms run win ready
    exact ⟨_,_,_,.normal ready call,bill⟩
  | cached loaded bits =>
    cases run with
    | empty _ _ _ _ same => exact ⟨_,_,_,.empty same,by omega⟩
    | pause arr width f stop =>
      obtain ⟨_,_,_,go,next,cost⟩ := suspend win loaded bits stop
      exact ⟨_,_,_,.paused stop loaded bits go next,by omega⟩
    | cut arr f pivot c same pos width l r first last =>
      obtain ⟨out,k,call,price⟩ := fork win loaded bits pivot
      obtain ⟨low,high⟩ := win.children pivot
      obtain ⟨_,_,_,head,_,headFee⟩ := refine_arms first low (.fresh low call.left.1)
      obtain ⟨_,_,_,tail,_,tailFee⟩ := refine_arms last high (.fresh high call.right.1)
      dsimp only [close] at headFee tailFee
      change k+8+Dynamic.bank out.left+Dynamic.bank out.right≤_ at price
      exact ⟨_,_,_,.cut c same pos loaded bits call head tail,by omega⟩

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
