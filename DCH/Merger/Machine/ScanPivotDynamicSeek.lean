module

public import DCH.Merger.Machine.ScanPivotDynamicExchange
public import DCH.Merger.Machine.ScanPivotSeedPass
import Mathlib.Tactic

/-! Initialize by running two monotonically advancing fingers on the actual source. The same Passed and Limit invariants used by creation justify each comparison and each link step. -/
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

open EqualityIndex.Pivot.Shared.Incremental
variable {table : CandidateTable S} {i j : ℕ} {col : ℝ} {incl : Bool}

def accept_ (heap : Storage) (incl : Bool) (col : ℝ) : Ptr → Prop
  | .cell i => ∃v,decode heap i=some v ∧ passes incl col v.point.1
  | _ => False

inductive Seek (heap : Storage) (t : Tape Ptr) (incl : Bool) (col : ℝ) :
    Ptr → Ptr → ℕ → Prop
  | stop {u} (done : ¬accept_ heap incl col u) : Seek heap t incl col u u 1
  | more {u v k} (ok : accept_ heap incl col u)
      (rest : Seek heap t incl col (t.next u) v k) :
      Seek heap t incl col u v (k+1)

theorem count (mem : Memory heap loc table xs) : xs.length=table.data.size := by
  simpa using congrArg List.length mem.labels

theorem compare (mem : Memory heap loc table xs) (lt : i<table.data.size) :
    accept_ heap incl col (row xs (i+1)) ↔ passes incl col table.data[i].p.1 := by
  have within : i<xs.length := by rw [count mem];exact lt
  have data_ := congrArg (fun ys => ys[i]?) mem.labels
  simp only [List.getElem?_map,List.getElem?_eq_getElem within,
    List.getElem?_eq_getElem (show i<table.data.toList.length by simpa using lt),
    Option.map_some,Option.some.injEq,Array.getElem_toList,Function.comp_apply] at data_
  rw [row_real within,accept_,data_]
  simp only [Option.some.injEq,exists_eq_left',CandidateWindow.view]

theorem seek {i : ℕ} (mem : Memory heap loc table xs)
    (start : Passed table incl col i) (stop : Limit table incl col j) :
    ∃k, Seek heap (source heap xs) incl col (row xs (i+1)) (row xs (j+1)) k ∧ k+i=j+1 := by
  rcases lt_trichotomy i j with lt|same|gt
  · have real := lt.trans_le stop.1.1
    have step : Passed table incl col (i+1) :=
      ⟨real,fun a h l => stop.1.2 a h (by omega)⟩
    obtain ⟨k,tail,paid⟩ := seek mem step stop
    have edge := (maps mem.segment (i+1) (by rw [count mem];exact real)).1
    rw [←edge] at tail
    exact ⟨_,.more ((compare mem real).mpr (stop.1.2 i real lt)) tail,by omega⟩
  · subst j
    refine ⟨_,.stop ?_,by omega⟩
    rcases start.1.lt_or_eq with lt|eq
    · exact mt (compare mem lt).mp (stop.2 lt)
    · rw [eq,←count mem,row_final]
      exact id
  · have lt := gt.trans_le start.1
    exact (stop.2 lt (start.2 j lt gt)).elim
termination_by j-i
decreasing_by omega

inductive Collect (t : Tape Ptr) (stop : Ptr) : Ptr → List Ptr → Prop
  | end_ : Collect t stop stop []
  | more {x rest} (ne : x≠stop) (next : Collect t stop (t.next x) rest) :
    Collect t stop x (x::rest)

theorem collect {i : ℕ} (mem : Memory heap loc table xs)
    (ord : i≤j) (bound : j≤xs.length) :
    Collect (source heap xs) (row xs (j+1)) (row xs (i+1))
      (((xs.drop i).take (j-i)).map Ptr.cell) := by
  rcases ord.lt_or_eq with lt|rfl
  · have ei : i<xs.length := by omega
    have ne : row xs (i+1)≠row xs (j+1) := by
      rw [row_real ei]
      rcases bound.lt_or_eq with le|eq
      · rw [row_real le]
        intro same
        exact lt.ne ((List.Nodup.getElem_inj_iff mem.segment.unique).mp (Ptr.cell.inj same))
      · rw [eq,row_final]
        simp
    rw [List.drop_eq_getElem_cons ei,show j-i=j-(i+1)+1 by omega,List.take_succ_cons,
      List.map_cons,←row_real ei]
    exact .more ne (by rw [source,(maps mem.segment _ ei).1];exact collect mem lt bound)
  · rw [Nat.sub_self,List.take_zero,List.map_nil]
    exact .end_
termination_by j-i
decreasing_by omega

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
