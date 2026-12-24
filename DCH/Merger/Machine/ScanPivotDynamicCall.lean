module

public import DCH.Merger.Machine.ScanPivotJoinExtracted
public import DCH.Splitter.ProbeDynamicInvoke
import Mathlib.Tactic

/-! Ordinary splitter layouts use actual source pointers at all levels. The index and its single saved finger are independent of absolute source offsets. The numeric token is a logical invariant and is never looked up at runtime. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Ordinary
open Dynamic
open ProbeTree.Replay

structure Index where
  tree : Tower Ptr 0
  finger : Finger Ptr

def Loaded (xs : List ℕ) (z : Index) (spent : ℕ) : SearchToken → Prop
  | .numeric n c st => items z.tree=xs.map Ptr.cell ∧ xs.length=n ∧ ValidHistory st ∧
      Resident (row xs) c (st.moves+2) spent z.finger
  | .gap .. => False

def credit (z : Index) (spent : ℕ) : SearchToken → ℕ
  | .numeric _ _ st => Dynamic.bank z.tree+account st spent
  | .gap .. => 0

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Index} {spent : ℕ}

theorem ordered {tree : Tower Ptr 0} {n : ℕ} (seq : items tree=xs.map Ptr.cell) (eq : xs.length=n) :
    Fits (row xs) 0 n (items tree) := by
  rw [seq]
  refine ⟨by simp [eq],?_⟩
  intro i h
  rw [List.length_map] at h
  rw [List.getElem_map,Nat.zero_add,row_real h]

def close (tree : Tower Ptr 0) : Index := ⟨tree,⟨.start,.rise tree⟩⟩

theorem fresh {sl : Slice (SiteInput S)} {tree : Tower Ptr 0} (win : Window heap loc sl xs)
    (seq : items tree=xs.map Ptr.cell) :
    Loaded xs (close tree) 0 (numericToken (PayloadState.fresh sl)) ∧
      credit (close tree) 0 (numericToken (PayloadState.fresh sl))=Dynamic.bank tree := by
  obtain ⟨l,r,k,short,rep⟩ := Dynamic.ready (ordered seq win.length)
  exact ⟨⟨seq,win.length,ProbeTree.Replay.initial,l,r,k,short.trans (Nat.zero_le _),rep⟩,rfl⟩

def all : Ptr → Bool × Bool
  | .cell _ => (true,true)
  | .start => (true,false)
  | .high => (false,true)

theorem all_marks (n : ℕ) (eq : xs.length=n) :
    Marks n (row xs) all (Slice.all n) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    rcases lt_or_ge i xs.length with lt|ge
    · rw [row_real lt]
      simp [all,ProtectedColoring.inspect,Slice.all,show i<n by omega]
    · rw [show i=xs.length by omega,row_final]
      simp [all,ProtectedColoring.inspect,Slice.all,eq]

variable {old : Ptr → Bool × Bool}

theorem issue (win : Window heap loc s.rows xs) (ready : Loaded xs z spent (numericToken s))
    (prev : Marks s.rows.size (row xs) old s.old) (f : PayloadQuery s p q) :
    let call := (s.state.shrink f.change).query (s.rows.oracle _ f.colors f.bits)
    ∃out k,Invoke z.tree s.rows.size (source heap xs) z.finger old
      (evaluate heap p.redExit q.blueExit) out k ∧
      Corresponds z.tree (row xs) s.state spent call.rounds k call.reply out := by
  obtain ⟨seq,len,hist,ready_⟩ := ready
  exact invoke (ordered seq len) win.mapping prev (win.marks f.bits) ready_ hist f.change _

end Ordinary

end DCH.Merger.Physical.PaperReplace.Direct.Junction
