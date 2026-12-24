module

public import DCH.Merger.Machine.ScanPivotJoinRows
import Mathlib.Tactic

/-! A slice is a contiguous part of the actual source chain. Restrict the link and payload invariants using the frame proof. The lists here denote existing addresses and are never materialized by the splitter. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open CandidateWindow
variable {h : Storage} {X : Finset Point} {table : CandidateTable X} {loc : Point → ℕ}
  {xs : List ℕ} {sl : Slice (SiteInput X)}

def segmentOf (xs : List ℕ) (sl : Slice (SiteInput X)) :=
  (xs.drop sl.first).take sl.size

theorem Segment.restrict (data_ : Segment h xs) (sl : Slice (SiteInput X)) :
    Segment h (segmentOf xs sl) := by
  obtain ⟨u,f⟩ := data_.forward
  obtain ⟨v,b⟩ := data_.back
  have parts : xs.take sl.first++segmentOf xs sl++(xs.drop sl.first).drop sl.size=xs := by
    rw [segmentOf,List.append_assoc,List.take_append_drop,List.take_append_drop]
  exact middle (a:=u) (b:=v) (xs:=xs.take sl.first) (zs:=(xs.drop sl.first).drop sl.size)
    (by rw [parts];exact f) (by rw [parts];exact b) (by rw [parts];exact data_.unique)

structure Window (h : Storage) (loc : Point → ℕ) (sl : Slice (SiteInput X)) (ys : List ℕ) : Prop where
  segment : Segment h ys
  labels : ys.map (decode h)=sl.items.map (some ∘ view)
  names : ys.map (fun i => FingerTree.Code.read h i 2)=sl.items.map (fun q => some (.ptr (loc q.p)))

private theorem restrict {α : Type} {f : ℕ → α} {g : SiteInput X → α}
    (aligned : xs.map f=sl.data.toList.map g) : (segmentOf xs sl).map f=sl.items.map g := by
  have items : (sl.data.toList.drop sl.first).take sl.size=sl.items := by
    apply List.ext_getElem
    · have := sl.bound
      simp [Slice.size]
      omega
    · intro i hi lt
      rw [List.getElem_take,List.getElem_drop,sl.atIndex i (by simpa using lt)]
      rfl
  rw [segmentOf,List.map_take,List.map_drop,aligned,←List.map_drop,←List.map_take,items]

theorem Memory.slice (mem : Memory h loc table xs) (base : sl.data=table.data) :
    Window h loc sl (segmentOf xs sl) :=
  ⟨mem.segment.restrict sl,restrict (by rw [base];exact mem.labels),restrict (by rw [base];exact mem.names)⟩

variable {i : ℕ} {red blue : Option Point} {c : ProtectedColoring sl.size}

theorem Window.length (mem : Window h loc sl xs) : xs.length=sl.size := by
  simpa using congrArg List.length mem.labels

theorem Window.read (mem : Window h loc sl xs) (lt : i<sl.size) :
    ∃p,row xs (i+1)=.cell p ∧ decode h p=some (view (sl.get i lt)) ∧
      FingerTree.Code.read h p 2=some (.ptr (loc (sl.get i lt).p)) := by
  have hi : i<xs.length := mem.length ▸ lt
  have a := congrArg (fun q => q[i]?) mem.labels
  have b := congrArg (fun q => q[i]?) mem.names
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem
    (show i<sl.items.length by simpa using lt),Option.map_some,Option.some.injEq,sl.atIndex i lt] at a b
  exact ⟨xs[i],row_real hi,a,b⟩

theorem Window.marks (mem : Window h loc sl xs)
    (realized : sl.Realizes (fun q => q.test red blue) c) :
    Marks sl.size (row xs) (evaluate h red blue) c := by
  intro i hi
  cases i with
  | zero => simp [evaluate,row,ProtectedColoring.inspect]
  | succ i =>
    rcases lt_or_ge i sl.size with lt|ge
    · obtain ⟨p,eq,read_,_⟩ := mem.read lt
      rw [eq,←realized i lt]
      simp only [evaluate,read_,Option.map_some,Option.getD_some]
      rfl
    · have at_ : row xs (i+1)=.high := by rw [show i=xs.length by have := mem.length;omega,row_final]
      rw [at_]
      have := c.beforeBlue.isLt
      have := c.redEnd.isLt
      simp [evaluate,ProtectedColoring.inspect]
      omega

end DCH.Merger.Physical.PaperReplace.Direct.Junction
