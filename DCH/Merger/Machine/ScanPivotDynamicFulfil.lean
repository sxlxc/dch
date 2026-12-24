module

public import DCH.Merger.Machine.ScanPivotDynamicRefined
import Mathlib.Tactic

/-! A successful special query passes the two physical child trees to the two arms of the same JoinExecution. The source field of the selected record supplies its public handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {full : Slice (SiteInput S)}
  {p q : PointCertificate S T G} {fallback : SiteInput S}
  {ys : List ℝ} {j : SplitterJoin.Closed ys} {z : Joined Ptr}
  {a : JoinQuery j p q (chainRecord S fallback)} {l r : TreeSplitter.Open ℝ} {x : ℝ} {i : ℕ}

variable {E : Finset Point}
  {m n : ℕ} {left right : Ordinary.Descriptor}

open Reestablish
def Held (heap : Storage) (loc : Point → ℕ)
    {u v : SiteEnd S T G} (sites : HeldSites tab u v) (book : List Ordinary.Descriptor) (n : ℕ) :=
  Ordinary.Installed heap loc tab (Exchange.stored sites) book n

theorem append {xs ys : List (Exchange.Record tab T G)}
    {f g : List Ordinary.Descriptor}
    (a : Ordinary.Installed heap loc tab xs f m) (b : Ordinary.Installed heap loc tab ys g n) :
    Ordinary.Installed heap loc tab (xs++ys) (f++g) (m+n) := by
  induction a with
  | nil => simpa using b
  | cons win ready tail ih =>
    rw [List.cons_append,List.cons_append,Nat.add_assoc]
    exact .cons win ready ih

theorem Held.append {u v w : SiteEnd S T G} {s : HeldSites tab u v} {t : HeldSites tab v w}
    {f g : List Ordinary.Descriptor} (a : Held heap loc s f m) (b : Held heap loc t g n) :
    Held heap loc (s.append t) (f++g) (m+n) := by
  unfold Held
  rw [Exchange.stored_append]
  exact Gaps.append a b

inductive Fulfil (heap : Storage) (loc : Point → ℕ) (xs : List ℕ)
    (p q : PointCertificate S T G) (z : Joined Ptr) (tab : CandidateTable S)
    (arr : AlignedArray (UpperChain (discretize T G)) p.origin.1 q.origin.1) :
    HeldSites tab (.selected p) (.selected q) → List Ordinary.Descriptor → ℕ → ℕ → Prop
  | pause {cell : HeldCell tab (.selected p) (.selected q)} {y k}
      (run : Special z (source heap xs) (evaluate heap (some p.right) (some q.left))
        (header z).1.input z.start z.stop (.pause y) k) :
      Fulfil heap loc xs p q z tab arr (.step cell (.done _))
        [pointer y xs (numericToken cell.active.saved)] ((header z).2+k+(header y).2)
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
      Fulfil heap loc xs p q z tab arr (h.append t) (A++B) ((header z).2+k+8+m+n) (e+f)

theorem named (win : Window heap loc full xs) (lt : i<full.size) {out : Pieces Ptr}
    (ok : out.Valid (xs.map Ptr.cell) (i+1)) :
    ∃u,out.focus=.cell u ∧ FingerTree.Code.read heap u 2=some (.ptr (loc (full.get i lt).p)) := by
  obtain ⟨u,eq,_,name_⟩ := win.read lt
  have hi : i<xs.length := by rw [win.length];exact lt
  have hit := ok.2.1
  rw [Nat.add_sub_cancel,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,←row_real hi,eq] at hit
  exact ⟨_,(Option.some.inj hit).symm,name_⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
