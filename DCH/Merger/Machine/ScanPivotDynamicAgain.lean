module

public import DCH.Merger.Machine.ScanPivotDynamicStamped
import Mathlib.Tactic

/-! The first special split constructs its header from the packet. A later split consumes the already stored header. When the later split pauses, a single digit read suffices to refresh it. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter Reestablish

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {full : Slice (SiteInput S)}
  {p q : PointCertificate S T G} {fallback : SiteInput S}
  {ys : List ℝ} {j : SplitterJoin.Closed ys} {z y : Joined Ptr}

def shift (h : Header) (y : Joined Ptr) : Header :=
  { h with left := (Ordinary.edge true y.left).bind address }

theorem shifted (src : z.rows=xs.map Ptr.cell) (dst : y.rows=xs.map Ptr.cell)
    (same : y.stop=z.stop) : shift (header z).1 y=(header y).1 := by
  obtain ⟨l,r,_,h⟩ := header_ok src
  obtain ⟨l',r',_,h'⟩ := header_ok dst
  rw [same] at h'
  rw [shift,l.trans l'.symm,r.trans r'.symm,h.trans h'.symm]
  rfl

inductive Again (heap : Storage) (loc : Point → ℕ) (xs : List ℕ)
    (p q : PointCertificate S T G) (z : Joined Ptr) (tab : CandidateTable S)
    (arr : AlignedArray (UpperChain (discretize T G)) p.origin.1 q.origin.1) :
    HeldSites tab (.selected p) (.selected q) → List Ordinary.Descriptor → ℕ → ℕ → Prop
  | pause {cell : HeldCell tab (.selected p) (.selected q)} {y k}
      (run : Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input z.start z.stop (.pause y) k)
      (updated : shift (header z).1 y=(header y).1) :
      Again heap loc xs p q z tab arr (.step cell (.done _))
        [pointer y xs (numericToken cell.active.saved)] (k+6)
        (opening cell.active.saved y.start y.stop true+y.saved)
  | cut {c : PointCertificate S T G} {pos : c.origin.1∈Set.Icc p.origin.1 q.origin.1}
      {h : HeldSites tab (.selected p) (.selected c)} {t : HeldSites tab (.selected c) (.selected q)}
      {out : Pieces Ptr} {u k i sl sr F H A B m n e f}
      (run : Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input z.start z.stop (.cut out) k)
      (focus : out.focus=.cell u)
      (name_ : FingerTree.Code.read heap u 2=some (.ptr (loc c.origin)))
      (a : KeptPayloads tab F h) (b : KeptPayloads tab H t)
      (head : Ordinary.Issued heap loc (discretize T G) (.selected p) (.selected c) (.fresh sl)
        (arr.split (upperChain_increasing _) c.origin.1 pos).left F
        (xs.take (i+1)) (Ordinary.vacant out.left) (Dynamic.bank out.left) A m e)
      (tail : Ordinary.Issued heap loc (discretize T G) (.selected c) (.selected q) (.fresh sr)
        (arr.split (upperChain_increasing _) c.origin.1 pos).right H
        (xs.drop i) (Ordinary.vacant out.right) (Dynamic.bank out.right) B n f) :
      Again heap loc xs p q z tab arr (h.append t) (A++B) (k+8+m+n) (e+f)

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
