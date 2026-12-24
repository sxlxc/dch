module

public import DCH.Merger.Machine.ScanPivotJoinTape
public import DCH.Merger.Machine.ReplaceDirectCandidateRead
public import DCH.Merger.Machine.ScanPivotBacklinks
import Mathlib.Tactic

/-! A joined query reads the actual source heap in either orientation. The two flanks supply both incident slopes, and field two supplies the locator of any reported point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open CandidateWindow EqualityIndex

def decode (h : Storage) (i : ℕ) : Option Row := do
  let (p,l) ← CandidateRead.flank h (.ptr i) 8
  let (_,r) ← CandidateRead.flank h (.ptr i) 1
  return raw l p r

def color (v : Row) (red blue : Option Point) : Bool × Bool :=
  (red.any (fun z => decide (v.point.1 ≤ z.1) ||
    v.right.any (fun m => decide (v.point.2+m*(z.1-v.point.1) ≤ z.2))),
   blue.any (fun z => decide (z.1 ≤ v.point.1) ||
    v.left.any (fun m => decide (v.point.2+m*(z.1-v.point.1) ≤ z.2))))

def evaluate (h : Storage) (red blue : Option Point) : Ptr → Bool × Bool
  | .start => (true,false)
  | .high => (false,true)
  | .cell i => ((decode h i).map (fun v => color v red blue)).getD (false,false)

variable {h : Storage} {root : ℕ} {pre src : List Cell} {X : Finset Point}
  {table : CandidateTable X} {loc room : Point → ℕ}

theorem read_rows (path : Thread h root (pre++src)) :
    (src.map Cell.addr).map (decode h)=
      (rows (pre.map Cell.point).getLast? none (src.map Cell.point)).map some := by
  induction src generalizing pre with
  | nil => rfl
  | cons c tail ih =>
    have here := Position.fromThread path
    have one : CandidateRead.flank h (.ptr c.addr) 8=some (c.point,pre.getLast?.map Cell.point) :=
      CandidateRead.flank_eq here.own here.before here.pred
    have two : CandidateRead.flank h (.ptr c.addr) 1=some (c.point,tail.head?.map Cell.point) :=
      CandidateRead.flank_eq here.own here.after_ here.succ
    have rest := ih (pre:=pre++[c]) (by rw [List.append_assoc];exact path)
    have same : ((pre++[c]).map Cell.point).getLast?=some c.point := by simp
    rw [same] at rest
    simp only [List.map_cons,rest,rows,List.getLast?_map,List.head?_map,decode,one,two]
    cases tail.head? <;> rfl

structure Memory (h : Storage) (loc : Point → ℕ) (table : CandidateTable X) (xs : List ℕ) : Prop where
  segment : Segment h xs
  labels : xs.map (decode h)=table.data.toList.map (some ∘ view)
  names : xs.map (fun i => FingerTree.Code.read h i 2)=
    table.data.toList.map (fun q => some (.ptr (loc q.p)))

theorem memory (path : Thread h root src) (name : ∀q∈src,Routing h loc room q)
    (points : src.map Cell.point=UpperChain X) (table : CandidateTable X) :
    Memory h loc table (src.map Cell.addr) := by
  refine ⟨⟨(List.nodup_cons.mp path.unique).2,⟨_,path.forward.2⟩,⟨_,path.backward.2⟩⟩,?_,?_⟩
  · have got := read_rows (pre:=[]) (src:=src) path
    rw [points] at got
    rw [←List.map_map,canonical]
    exact got
  · change _=table.data.toList.map ((fun p => some (Word.ptr (loc p))) ∘ SiteInput.p)
    rw [List.map_map,←List.map_map (g:=fun p => some (Word.ptr (loc p))),table.points,
      ←points,List.map_map]
    exact List.map_congr_left (fun q hq => (name _ hq).backlink)

end DCH.Merger.Physical.PaperReplace.Direct.Junction
